(* SBC7_16526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16526_00 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD---_1LA0RF_1LF0LB_0LA0LF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD---_1RA0LF_1RF0RB_0RA0RF_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16526_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD---_1LA1RB_1LF0LB_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD---_1RA1LB_1RF0RB_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16526_02 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD0RB_1LE1RA_0LF---_0LA0RG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16526_03 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD0RB_1LE1RA_0LF---_0LA1LD_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16526_04 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LE_0RE0LA_1RF---_1LA0RC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RE_0LE0RA_1LF---_1RA0LC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16526_05 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LG_0RE0LA_1RF---_1LA0RC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RG_0LE0RA_1LF---_1RA0LC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16526_06 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD---_0RE1LE_1LA0RG_1LC1RD_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16526_07 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LC_0LE0RF_1LA0RC_1RE---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16526_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LE_0LE0RF_1LA0RC_1RE---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16526_09 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LE_1LB0RF_1LA0RC_1RE---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_16526_10 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD1LD_0LE0RD_1LA0LD_0RG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD1RD_0RE0LD_1RA0RD_0LG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16526_11 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;0] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16526_12 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_0LE0LF_1LA1LC_0LE1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_16526_13 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0RA_0LE0LA_1LB1LD_0LC0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD0LA_0RE0RA_1RB1RD_0RC0RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16526_14 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0RB_0RE0LF_1LF0LB_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD0LB_0LE0RF_1RF0RB_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
