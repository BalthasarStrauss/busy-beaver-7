(* SBC7_3359.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3359) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_0RE1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_0LE1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3359_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_0RE1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_0LE1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_0RE1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_0LE1RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1LA1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1RA1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3359_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1LA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1RA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1LA1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1RA1RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1LB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1RB1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1LB1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1RB1RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1LG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1RG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1LG1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1RG1RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3359_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1RE1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1LE1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3359_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1LE1RB_1LF1LC_1RE1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1RE1LB_1RF1RC_1LE1RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_3359_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LG_1RE1RB_1LF1LE_0LD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RG_1LE1LB_1RF1RE_0RD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3359_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC0LD_0RA1LE_0LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC0RD_0LA1RE_0RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3359_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LC1RB_0LA1LE_0LF0LG_0RA1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RC1LB_0RA1RE_0RF0RG_0LA1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
