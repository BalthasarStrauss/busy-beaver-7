(* SBC7_13651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_00 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_01 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_02 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_03 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_04 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_05 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_06 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE---_0LG0LF_1LG0LD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE---_0RG0RF_1RG0RD_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13651_07 : ~halts (TM_from_str "1RB0LD_0RC0RA_1RD0LG_0RE1RA_1RF---_1LG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13651_08 : ~halts (TM_from_str "1RB0LD_0RC0RA_1RD0LG_0RE1RA_1RF---_1RG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13651_09 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0RA_1LG1LF_0LA---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE0LA_1RG1RF_0RA---_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13651_10 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE0RB_0RA1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE0LB_0LA1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13651_11 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE0RG_0RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE0LG_0LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13651_12 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD1LE_0LE1RG_0RF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD1RE_0RE1LG_0LF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_13651_13 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD1RC_1LE0RG_---1LF_1LA0RE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD1LC_1RE0LG_---1RF_1RA0LE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13651_14 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD---_0LE0RG_1RA1RF_1LG0RA_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G C [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
