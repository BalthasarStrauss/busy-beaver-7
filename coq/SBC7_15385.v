(* SBC7_15385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15385_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1LF_1LE0RA_1LC1LF_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB1RF_1RE0LA_1RC1RF_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F D [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15385_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1LF_1RE---_1LC0RG_0RG1RE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1LF_1RE---_1LC0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RF_1RE---_1LC0LC_0RG1LE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RF_1RE---_1LC0RG_0RG1LG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RF_1RE---_1LE0LC_0RG1LE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RF_1RE---_1LE0LC_0RG1LE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RF_1RE---_1LE0LC_0RG1LE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RF_1RE---_1LE0LC_0RG1LG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RF_1RE---_1LE0LC_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RG_1RE---_1LF0LC_0RB0LC_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15385_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RG_1RE---_1LF0RF_0RB0LC_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15385_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1RG_1RE---_1LF0RF_0RB0LF_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15385_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RA1RE_0RC---_1LB1LG_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15385_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RA1RE_0RC---_1LB1LG_1RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
