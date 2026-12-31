(* SBC7_14241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14241_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE0LD_1LC0RD_0LB0RA_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14241_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE0LD_1LE0RA_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1LE0RD_1RE0LA_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14241_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RG0LD_1LE0RA_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1LG0RD_1RE0LA_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14241_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RG0LD_1LE1LE_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1LG0RD_1RE1RE_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14241_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_---0RE_0LF1RA_0RB0LG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14241_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_---0RE_1LC1RA_0RE0LG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14241_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_0LB0RE_0LF1RA_0RB0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14241_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_0RE0LC_0LF1RA_0RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14241_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_0RE0LC_1LC1RA_0RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14241_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_0RE0LC_1LC1RA_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14241_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_1RE0LB_0RF1RA_---0RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD1RC_1LE0RB_0LF1LA_---0LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14241_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LC_1RE0LB_0RF1RA_---0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD1RC_1LE0RB_0LF1LA_---0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14241_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF1LD_1RE---_0RB0RE_1LA0LB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_14241_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LG1LD_0LE1RA_1LF---_1LC0LE_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RG1RD_0RE1LA_1RF---_1RC0RE_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14241_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_0LE0LA_1LC---_1RF1RA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
