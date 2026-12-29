(* SBC7_809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_809_00 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LD1RE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RD1LE_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_809_01 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LD1RE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RD1LE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_809_02 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LG1RE_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RG1LE_0LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_809_03 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LB_0LG0RF_0LG1RE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RB_0RG0LF_0RG1LE_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_809_04 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0RD_0LE0RE_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0LD_0RE0LE_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_809_05 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0RD_0RF0LB_1RD1LC_1RB1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_809_06 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0RD_1LG0RE_0LF0LA_1RD0LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0LD_1RG0LE_0RF0RA_1LD0RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_809_07 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0RD_1RF0RE_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0LD_1LF0LE_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_809_08 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0RD_1RF1LC_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0LD_1LF1RC_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_809_09 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0RD_1RG1LA_1RG1LF_0LG1LD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0LD_1LG1RA_1LG1RF_0RG1RD_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_809_10 : ~halts (TM_from_str "1RB---_1LC1LE_0LG0LD_1RA1LG_1RF0RE_1RD0RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_809_11 : ~halts (TM_from_str "1RB---_1LC1LE_0RA0LD_1RA0LG_1RF1RE_0RD0RA_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_809_12 : ~halts (TM_from_str "1RB---_1LC1LE_0RB0LD_1RA0LG_1RF1RE_0RD0RA_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_809_13 : ~halts (TM_from_str "1RB---_1LC1LE_0RB1RD_0LA0RC_1LF1RE_1RE1LG_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LB1LD_0RA0LC_1RF1LE_1LE1RG_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_809_14 : ~halts (TM_from_str "1RB---_1LC1LE_0RB1RD_1RF0LB_1RC0LB_1LE1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
