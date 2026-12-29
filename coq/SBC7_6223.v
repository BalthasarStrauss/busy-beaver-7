(* SBC7_6223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_00 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE0RG_0LF---_1RC0LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE0LG_0RF---_1LC0RA_0RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6223_01 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE1LF_0LF---_1RG0LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE1RF_0RF---_1LG0RA_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_02 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE1RC_0LF1LG_1RC0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE1LC_0RF1RG_1LC0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_03 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE1RG_0LF---_1RC0LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE1LG_0RF---_1LC0RA_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_04 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE1RG_0LF---_1RC0LA_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE1LG_0RF---_1LC0RA_0LD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6223_05 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE1RG_0LF---_1RG0LA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE1LG_0RF---_1LG0RA_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6223_06 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LA1LD_1RE0LG_1RA1RD_0RD---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6223_07 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LA1LD_1RE0LG_1RA1RD_0RD---_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_08 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD0LA_0LE1RF_1RF0LG_1RC0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_09 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD0LA_0LE1RF_1RF1LG_1RC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_10 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD0LA_0LE1RG_1RF0LG_1RC---_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_11 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD0LE_1LE0RE_0LF0RG_1RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_1RD0RE_1RE0LE_0RF0LG_1LG0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_12 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LA_0RE0LG_0LA1RC_1LA0RD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_13 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LA_0RE1LG_0LA1RC_0LE0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6223_14 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LA_0RE1LG_0LA1RC_1LA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
