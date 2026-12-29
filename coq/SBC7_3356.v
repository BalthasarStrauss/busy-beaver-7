(* SBC7_3356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3356_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LE1RB_1LF1LC_0LG1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1RE1LB_1RF1RC_0RG1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LE1RB_1LF1LC_0LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1RE1LB_1RF1RC_0RG1RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LE1RB_1LF1LC_1LG1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1RE1LB_1RF1RC_1RG1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LE1RB_1LF1LC_1LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1RE1LB_1RF1RC_1RG1RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LE1RB_1LF1LC_1LG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1RE1LB_1RF1RC_1RG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1LE1RB_1LF1LC_1LG1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1RE1LB_1RF1RC_1RG1RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_3356_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1RE1RB_1LF1LE_0LG1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1LE1LB_1RF1RE_0RG1RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_3356_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LB_1RE1RB_1LF1LE_1LG1LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RB_1LE1LB_1RF1RE_1RG1RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3356_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LE_1RC0RF_1LC1LC_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3356_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LE_1RC1LF_1LA1RB_1LG0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3356_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_0RE---_1RF0LD_1LC1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_0LE---_1LF0RD_1RC1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1LE1RB_1LF1LC_0LB1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1RE1LB_1RF1RC_0RB1RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3356_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1LE1RB_1LF1LC_0LB1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1RE1LB_1RF1RC_0RB1RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1LE1RB_1LF1LC_0LB1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1RE1LB_1RF1RC_0RB1RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3356_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1LE1RB_1LF1LC_0LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1RE1LB_1RF1RC_0RG1RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
