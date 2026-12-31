(* SBC7_14640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14640_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_1RD1LE_1LA0LE_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14640_01 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RF1RD_0LE---_0RG0LC_1LD1RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14640_02 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG0LD_1LE0RC_1RE0LB_1RD---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14640_03 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1RD_1LE0LG_0RF0LD_0RC1LB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14640_04 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1RD_1LE0LG_1LA0LD_0RC1LB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14640_05 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1RD_1LE0LG_1LA0LD_0RC1LB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14640_06 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1RD_1LE0LG_1LA0LD_0RC1LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14640_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1RD_1LE0LG_1LA0LD_0RC1LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14640_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1RD_1LE0LG_1LF0LD_0RC0RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14640_09 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RD1LC_1RF1LE_---0LC_0LE1RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14640_10 : ~halts (TM_from_str "1RB0RC_1LA0RG_---1LD_0LE0RA_1LF0RB_1RD0LE_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14640_11 : ~halts (TM_from_str "1RB0RC_1LA0RG_---1LD_0LE0RA_1LF0RB_1RD0LE_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14640_12 : ~halts (TM_from_str "1RB0RC_1LA0RG_---1LD_0LE0RA_1LF0RB_1RD0LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14640_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_---1LD_0LE0RA_1LF0RB_1RD0RC_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14640_14 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LB0RD_0LE---_1LF0RE_0LC0RE_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RB0LD_0RE---_1RF0LE_0RC0LE_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
