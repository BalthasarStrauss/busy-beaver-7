(* SBC7_14628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14628_00 : ~halts (TM_from_str "1RB0RC_0RC0LF_1RD1LE_0RE0LA_1LF0LB_0LC1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_1LD1RE_0LE0RA_1RF0RB_0RC1LG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14628_01 : ~halts (TM_from_str "1RB0RC_0RC0LG_1LD1RE_0LE0RA_0RF0LB_0LA1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14628_02 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD---_0RE1RE_0LF0RE_1LG0RA_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD---_0LE1LE_0RF0LE_1RG0LA_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14628_03 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD---_1LD1RE_0LF0RE_1LG0RA_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD---_1RD1LE_0RF0LE_1RG0LA_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_04 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RF_1RE0RB_1LB1RC_1RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_05 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LG---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RF_1RE0RB_1LB1RC_1RG---_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_06 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LG_1LE0LB_0RF1LC_1LA0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RG_1RE0RB_0LF1RC_1RA0RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_07 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LG_1LE0LB_1RB1LF_0LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RG_1RE0RB_1LB1RF_0RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_08 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0LB1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0RB1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_09 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LG_1LE0LF_1RB1LC_0RC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RG_1RE0RF_1LB1RC_0LC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_10 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LG_1LE0LF_1RB1LC_0RC0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RG_1RE0RF_1LB1RC_0LC0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14628_11 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD1RE_1LA0LB_0LE1LF_1LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD1LE_1RA0RB_0RE1RF_1RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14628_12 : ~halts (TM_from_str "1RB0RC_0RC0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14628_13 : ~halts (TM_from_str "1RB0RC_0RC0RA_0RD1RE_1LE1RF_0LF---_1RG0LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14628_14 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD1RD_1RE0RA_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
