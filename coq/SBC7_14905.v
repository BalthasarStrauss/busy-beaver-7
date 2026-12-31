(* SBC7_14905.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14905) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RB0LD_1RE1LF_0LF---_0RA1LB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LB0RD_1LE1RF_0RF---_0LA1RB_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_14905_01 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RE1RD_---1RC_0LF0LA_1RG1LB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E C [1] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14905_02 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0LD_0RE1LB_1RC0LA_0RA1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RG0LD_1RE1LF_0LF---_0RA1LB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LG0RD_1LE1RF_0RF---_0LA1RB_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14905_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE0LG_1RF0LF_1LG0RA_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE0RG_1LF0RF_1RG0LA_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14905_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD0RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD0LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE1RF_0RF1LB_0LG1RD_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14905_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE0RB_1LF1RD_0LB0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA---_0LB0RE_0LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA---_0RB0LE_0RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA---_0LB0RE_0LG0RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA---_0RB0LE_0RG0LA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA---_0LB0RE_0LG1RE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA---_0RB0LE_0RG1LE_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA---_0LB1LC_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA---_0RB1RC_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14905_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA---_0LB1LC_0LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA---_0RB1RC_0RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14905_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE0RE_0LB1RB_0LG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE0LE_0RB1LB_0RG1LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14905_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE1LG_0LB1RB_1RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE1RG_0RB1LB_1LA0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
