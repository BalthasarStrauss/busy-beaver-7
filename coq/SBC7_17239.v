(* SBC7_17239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_17239_00 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF1LD_0LE0RA_1LC0LB_1RA1RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C C F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17239_01 : ~halts (TM_from_str "1RB1RG_0LC0RD_---1LD_1LE0RE_1LA0RF_1LA0LG_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_---1RD_1RE0LE_1RA0LF_1RA0RG_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17239_02 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LE0RD_1LB0RG_1LF---_1RD1RB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17239_03 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LE0RD_1LB0RG_1LF---_1RD1RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17239_04 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RB1LA_1RE1RF_0LD0RC_1RA---_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17239_05 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RD0LD_1LE1RF_1LA0RC_0RE0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17239_06 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RE1RD_0RE0LC_1LF1RA_0LA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17239_07 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0LB_1RE---_1LF0RF_0RB0LC_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17239_08 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0LB_1RE---_1LF0RF_0RB0LF_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17239_09 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0LC_1RE---_1LF0RF_0RB0LF_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17239_10 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0LD_1RE---_1LF0RF_0RB0LF_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17239_11 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0LD_1RE0RE_1LB1RF_0RB1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17239_12 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0RB_1RE---_1LF0LA_0RC0LA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17239_13 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0RB_1RE---_1LF0LA_0RC0LC_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17239_14 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0RB_1RE---_1LF0RF_0RB0LA_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
