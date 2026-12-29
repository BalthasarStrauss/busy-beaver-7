(* SBC7_1043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1043_00 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RE_1RB0LE_1LG0LF_0LC0RF_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1043_01 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0LF0RE_0RC0LC_1RE1LD_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1043_02 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0LF0RE_0RC0LE_1RE0LE_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1043_03 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0LF0RE_0RC1LD_1RE0LE_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1043_04 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0RD0LE_1RA0LF_1LC1LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1043_05 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE0RB_0RG0LF_1LC1LG_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=000100 d1a=1 *)
Lemma sbc7_1043_06 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1RE0LF_1LD0RG_1LE0LC_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RD_1LE0RF_1RD0LG_1RE0RC_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;0;1;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=000100 d1a=01 *)
Lemma sbc7_1043_07 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LE_1RE0LF_1LD0RG_1LE0LD_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RE_1LE0RF_1RD0LG_1RE0RD_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;0;1;0;0] [1;1;1;1;1;1] [0;1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000000 d1=000100 d1a=1 *)
Lemma sbc7_1043_08 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LC_1LD0RG_1LE0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1LE0RC_1RD0LG_1RE0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;0;1;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=100000 d1a=10001 *)
Lemma sbc7_1043_09 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RA_1RE0LF_1LD0RG_1LE0LD_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD0LA_1LE0RF_1RD0LG_1RE0RD_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [1;0;0;0;0;0] [1;1;1;1;1;1] [1;0;0;0;1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1043_10 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RE_1LE1RG_0LG0LF_1LE0LG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1043_11 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RG_0LE0LE_1LC1LF_1RB1LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=000100 d1a=01 *)
Lemma sbc7_1043_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RA_1RE0LF_1LD0RG_1LE0LD_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LA_1LE0RF_1RD0LG_1RE0RD_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;0;1;0;0] [1;1;1;1;1;1] [0;1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_1043_13 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0LF_1RE0RC_1RF1LB_0LG0LC_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1043_14 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RA_1RE0LF_1RF0RB_1LD0LG_1LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
