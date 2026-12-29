(* SBC7_724.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 724) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_724_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LG_0LB0RD_0RG1RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RG_0RB0LD_0LG1LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_724_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LG_0LB0RD_0RG1RA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RG_0RB0LD_0LG1LA_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_724_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LG_0LB0RD_0RG1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RG_0RB0LD_0LG1LC_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_724_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_0LE0LB_1LC1RG_1RE0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_724_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_0LE0LE_1LC1RG_1RE0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_724_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_0LE0LG_1LC1RG_1RE0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_724_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1RD_0LG1LE_1LC0LE_1RC1RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_724_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1RD_0RB1LE_1LC0LE_1RG1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_724_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1RD_0RB1LE_1LC0LE_1RG1RA_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_724_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG0LB_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_724_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG0RB_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_724_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG1LC_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_724_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG1RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_724_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG1RA_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_724_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG1RA_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
