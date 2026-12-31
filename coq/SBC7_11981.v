(* SBC7_11981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11981_00 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0RA_1LE0LG_1RF1LC_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD0LA_1RE0RG_1LF1RC_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11981_01 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0RA_1LE1LG_1RC1LC_1LD0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD0LA_1RE1RG_1LC1RC_1RD0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11981_02 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0RA_1LE1LG_1RF1LC_1LD0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD0LA_1RE1RG_1LF1RC_1RD0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11981_03 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LC_1RE1LC_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11981_04 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LC_1RE1RG_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11981_05 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LG_1LE1LD_1RF1LC_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1RG_1RE1RD_1LF1RC_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11981_06 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LG_1LE1LD_1RF1LC_1RD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1RG_1RE1RD_1LF1RC_1LD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11981_07 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD0LG_1LE0RE_1RF0LC_0LF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_1RD0RG_1RE0LE_1LF0RC_0RF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11981_08 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD1LG_1LE0RE_1RF0LC_0LF0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_1RD1RG_1RE0LE_1LF0RC_0RF0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11981_09 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD1RD_1RE1LF_---0RA_0LG0RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_1RD1LD_1LE1RF_---0LA_0RG0LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11981_10 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD1RD_1RE1LF_---1LA_0LG0RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_1RD1LD_1LE1RF_---1RA_0RG0LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11981_11 : ~halts (TM_from_str "1RB1RF_1LB1RC_0LD1LC_1RE1LC_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11981_12 : ~halts (TM_from_str "1RB1RF_1LB1RC_0LD1LC_1RE1RG_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11981_13 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RD0LC_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11981_14 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RE1LD_0LF0LC_1RD---_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
