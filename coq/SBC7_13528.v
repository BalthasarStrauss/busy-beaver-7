(* SBC7_13528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13528_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA1RB_1RF0LG_1LA0RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13528_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA1RB_1RF0LG_1LA0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13528_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA1RB_1RF1LG_1LA0RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13528_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA1RB_1RF1RG_1LA0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13528_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RF1LD_0RE1RA_0RF0LB_0LG0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13528_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD1LE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD1RE_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13528_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD1LE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD1RE_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13528_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RB_0LE1LA_1RD0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LB_0RE1RA_1LD0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13528_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RB_0LE1LA_1RD1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LB_0RE1RA_1LD1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13528_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RB_0LE1LA_1RD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LB_0RE1RA_1LD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13528_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13528_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13528_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RG_0LE1LA_1RD---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LG_0RE1RA_1LD---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13528_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RG_1LE1LA_---1RD_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LG_1RE1RA_---1LD_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13528_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RD_0RF0LE_1LA---_1RG1RB_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LD_0LF0RE_1RA---_1LG1LB_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
