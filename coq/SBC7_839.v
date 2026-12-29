(* SBC7_839.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 839) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_839_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_1RC1RE_1LF0RC_1LG0LC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_839_01 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_1RC1RE_1LF0RC_1LG0LE_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_839_02 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_1RC1RE_1LF0RC_1RG0LC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_839_03 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_1RC1RE_1LF0RC_1RG0LE_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_839_04 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1LA_1LE0RD_0RB0LC_1RD0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RF1RA_1RE0LD_0LB0RC_1LD0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_839_05 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1LA_1LE0RD_0RB0LC_1RG0LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RF1RA_1RE0LD_0LB0RC_1LG0RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_839_06 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1LA_1RE1LD_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_839_07 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1LD_1LE0RD_0RB0LC_1RD0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RF1RD_1RE0LD_0LB0RC_1LD0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_839_08 : ~halts (TM_from_str "1RB---_1LC1RD_1RA0LD_1LE0RF_0LC1LE_1RG0RB_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_839_09 : ~halts (TM_from_str "1RB---_1LC1RD_1RA0LD_1LE0RF_0LC1LE_1RG0RB_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_839_10 : ~halts (TM_from_str "1RB---_1LC1RD_1RD0LB_0LG0RE_1RF1RA_0RD0RF_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010111 d1=010101 d1a=01 *)
Lemma sbc7_839_11 : ~halts (TM_from_str "1RB---_1LC1RD_1RD0LC_0RE0RF_0LG0RB_1LE1RA_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011100 d1=011110 d1a=01111 *)
Lemma sbc7_839_12 : ~halts (TM_from_str "1RB---_1LC1RD_1RD1LB_0RA1LE_0RF0LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LD1RB_0LA1RE_0LF0RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] [0;1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_839_13 : ~halts (TM_from_str "1RB---_1LC1RD_1RE1LA_1LD0RB_1LF1RE_0LC1LG_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LE1RA_1RD0LB_1RF1LE_0RC1RG_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=110111 d1a=11111 *)
Lemma sbc7_839_14 : ~halts (TM_from_str "1RB---_1LC1RD_1RE1LD_1LB0RF_1RA1RE_0RE0LG_0LG1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.
