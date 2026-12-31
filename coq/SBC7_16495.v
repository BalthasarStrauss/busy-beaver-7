(* SBC7_16495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16495_00 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RA_1LB---_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16495_01 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16495_02 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE0RB_1LB1RG_0RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16495_03 : ~halts (TM_from_str "1RB1LG_0LC1RF_0RA1LD_0LE1RA_1LB---_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16495_04 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE1LD_1RE0RD_0RB1LE_---1RG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16495_05 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD0RB_0RE0LF_1LF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LD0LB_0LE0RF_1RF1LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16495_06 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16495_07 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16495_08 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RE1LD_1LB0RB_0LB0LG_0RD0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LE1RD_1RB0LB_0RB0RG_0LD0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16495_09 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RE1LD_1LB0RB_0RD0LB_0LD0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LE1RD_1RB0LB_0LD0RB_0RD0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16495_10 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RD_1LE0RF_1LG0RF_0LA1LF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LD_1RE0LF_1RG0LF_0RA1RF_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16495_11 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RD_1RE0LA_0RF0LE_1LC1RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16495_12 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RE_1LE0RA_1LD0RF_0LA1LF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LE_1RE0LA_1RD0LF_0RA1RF_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16495_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RE_1LE1LF_1LD0RF_0LA1LF_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LE_1RE1RF_1RD0LF_0RA1RF_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16495_14 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RE_1LE1RF_1LD0RF_0LA1LF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LE_1RE1LF_1RD0LF_0RA1RF_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
