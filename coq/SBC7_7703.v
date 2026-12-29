(* SBC7_7703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7703_00 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA0RC_1RG0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA0LC_1LG0LE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_7703_01 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA0RG_---0RE_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA0LG_---0LE_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7703_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RF---_1RB0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LF---_1LB0LG_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7703_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RF---_1RB0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LF---_1LB0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7703_04 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RF0RC_0RG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LF0LC_0LG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7703_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RF0RC_0RG0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LF0LC_0LG0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7703_06 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RF0RC_1RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LF0LC_1LG0LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7703_07 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RF0RC_1RG0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LF0LC_1LG0LE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7703_08 : ~halts (TM_from_str "1RB1LC_1LA0LD_1RD1RD_1LB0LE_1LG0RF_1RG---_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7703_09 : ~halts (TM_from_str "1RB1LC_1LA0LE_0RD0LB_1LE0RE_0LG0LF_0RG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_0LD0RB_1RE0LE_0RG0RF_0LG---_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7703_10 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD0LG_0LE---_1RF1LC_0RG1RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7703_11 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD0RG_0RE0LD_0LB0LF_1RD---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD0LG_0LE0RD_0RB0RF_1LD---_1LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7703_12 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD---_0RF0LB_1LB1LD_1RG1LF_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD---_0LF0RB_1RB1RD_1LG1RF_0LE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7703_13 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD---_0RF0LB_1LB1LD_1RG1LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD---_0LF0RB_1RB1RD_1LG1RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7703_14 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD---_0RF0LB_1LB1LF_1RG0RB_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD---_0LF0RB_1RB1RF_1LG0LB_0LE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
