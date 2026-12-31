(* SBC7_14015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE0LF_1RD0LG_---1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE0RF_1LD0RG_---1LC_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE1LF_1RD0LG_---1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE1RF_1LD0RG_---1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE1LF_1RD0LG_---1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE1RF_1LD0RG_---1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14015_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA1LD_1RE0LF_1RC1LF_---1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA1RD_1LE0RF_1LC1RF_---1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14015_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RF_1RB0LF_0LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LF_1LB0RF_0RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_05 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RF_1RB0LF_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LF_1LB0RF_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14015_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF1RD_1LG1RE_1LF0RB_---0LD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF1LD_1RG1LE_1RF0LB_---0RD_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14015_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LB_1RB0LG_0RF1RG_1RA---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RB_1LB0RG_0LF1LG_1LA---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14015_08 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF0LD_1RE0LA_1LB1RC_1RA1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF0RD_1LE0RA_1RB1LC_1LA1RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E E [0] [1] [1;1] [1] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14015_09 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_0LE0LA_0RE0LF_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_0RE0RA_0LE0RF_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_10 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_0LE0LA_0RE0LF_1RA1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_0RE0RA_0LE0RF_1LA1RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_11 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_0LE1RF_0RE0LF_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_0RE1LF_0LE0RF_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_12 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_0RE0LA_0RE0LF_1RA1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_0LE0RA_0LE0RF_1LA1RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_13 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_0RE1RF_0RE0LF_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_0LE1LF_0LE0RF_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14015_14 : ~halts (TM_from_str "1RB0LE_1LC0RB_0RD1LA_0RG1LE_0LF---_0RA1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0LD1RA_0LG1RE_0RF---_0LA1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
