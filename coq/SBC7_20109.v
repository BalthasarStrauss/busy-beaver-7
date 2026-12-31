(* SBC7_20109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20109_00 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_0LG0RF_1RA1RC_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20109_01 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_0LG0RF_1RA1RC_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20109_02 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_0LG0RF_1RA1RC_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20109_03 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_0LG0RF_1RA1RC_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20109_04 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_0LG0RF_1RA1RC_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20109_05 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_1LG0RF_1RA1RC_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20109_06 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_1LG0RF_1RA1RC_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20109_07 : ~halts (TM_from_str "1RB1RC_1LC---_1RE1RD_0RF0LE_1LF0RC_1RA1LG_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20109_08 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1LE1RE_1RF0LC_0RA0RA_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20109_09 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RG1LD_1LE0LF_0RA0LC_1RC---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RA_0LG1RD_1RE0RF_0LA0RC_1LC---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20109_10 : ~halts (TM_from_str "1RB1RC_1LC0LA_1LA0LD_1LE0RG_0RF0LB_1RD0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RA_1RA0RD_1RE0LG_0LF0RB_1LD0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20109_11 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RD0LB_1LC0RE_1RF0LB_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20109_12 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RD0LB_1LC0RE_1RF0LD_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20109_13 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0LD_0RA0LG_0RD0RF_0LA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20109_14 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
