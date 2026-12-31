(* SBC7_16886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_00 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LF_1LE1RG_0LB0RG_0LB---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16886_01 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_1RG1RE_---1LF_0RB0LE_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16886_02 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RF_0LE0RA_1LF0LE_1RG1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RC_1RD0LF_0RE0LA_1RF0RE_1LG1RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA0LF_0RE1RF_1LF1RB_0LB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16886_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_05 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB---_0RG1LE_1RF1RB_0RA1LB_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_06 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB---_1RF1LE_0LD0LF_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16886_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB---_1RF1LE_0LD0LG_0RA0RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_08 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB---_1RF1LE_0LD0LG_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16886_09 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB1LC_1RF1LE_0RC0LG_0RG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_10 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD---_0RG1LE_1RF1RB_0RA1LB_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_11 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD---_1RF1LE_0LD0LF_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16886_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD---_1RG1LE_0LD0LF_0RA0RF_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16886_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD---_1RG1LE_0LD0LF_0RA1LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16886_14 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD---_1RG1LE_0LD0LF_0RA1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
