(* SBC7_1068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1068_00 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_1RA1LE_0LD1LE_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1068_01 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_1RA1LE_0LD1LE_0RB0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1068_02 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_1RE1LD_1RB0LF_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1068_03 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RE_0LE1LD_1RA1RF_0RG0RC_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_1068_04 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RE_1LB1LE_0RA1LF_0RG1RC_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1068_05 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RG_1RE1LD_1RA0LF_0RA0RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1068_06 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LC_1RA1RE_0LC0RG_0RB0RE_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1068_07 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LC_1RA1RE_0LC0RG_0RB0RE_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_1068_08 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LF_1LE1LD_1LF1LC_1LG0RB_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RF_1RE1RD_1RF1RC_1RG0LB_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_1068_09 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LF_1LE1LD_1RE1LC_1LG0RB_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RF_1RE1RD_1LE1RC_1RG0LB_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_1068_10 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LF_1LE1LD_1RE1LC_1LG0RB_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RF_1RE1RD_1LE1RC_1RG0LB_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1068_11 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RA_1RB1LE_0LC1LD_0RG0RB_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1068_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RA_1RB1LE_0LC1LD_0RG0RB_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1068_13 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RA_1RB1LE_0LC1LD_0RG0RB_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_1068_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RB_1LB1LE_0LA0LF_0RG0LB_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.
