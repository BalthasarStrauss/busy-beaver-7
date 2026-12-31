(* SBC7_19941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19941_00 : ~halts (TM_from_str "1RB1LG_0LC1RD_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LD_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19941_01 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LB0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19941_02 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19941_03 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LG0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19941_04 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0LC_1LA0LA_1LC0RF_1RE1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0RC_1RA0RA_1RC0LF_1LE1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19941_05 : ~halts (TM_from_str "1RB1LG_0LC1RE_1RA1LD_1LB0RA_0RG0RF_1LB---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19941_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RA_1LB---_0RD0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19941_07 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE1RA_1LB---_0RG0RC_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19941_08 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RD1RD_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_0LD1LD_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19941_09 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LA1RD_1LE---_0RB0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RA1LD_1RE---_0LB0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19941_10 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LA1RD_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RA1LD_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19941_11 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD1RD_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RD1LD_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19941_12 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE0RD_1RE1RB_1LD0RF_0RC0LA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19941_13 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE1RD_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1RE1LD_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19941_14 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RA1RD_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LA1LD_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
