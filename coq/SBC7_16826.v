(* SBC7_16826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_00 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_01 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_02 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_03 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16826_04 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA1RF_1LE0RD_0LA0RB_0RE1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16826_05 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16826_06 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD0LG_0LE0RE_1RB1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RD_1RD0RG_0RE0LE_1LB1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16826_07 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD0RE_0LE0RG_1LA0LF_1RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_08 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16826_09 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD1LF_0LE0RA_---0LF_1LG0RC_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16826_10 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD1LG_0LE0RD_1RB1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RD_1RD1RG_0RE0LD_1LB1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_11 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD1RC_0LE1RF_1RB0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_12 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD1RF_0LE---_1RB0LB_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16826_13 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD1RF_0LE0RG_1RB0LB_1LA---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16826_14 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD0RC_1LE0RF_---0LF_0LA0LG_1LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
