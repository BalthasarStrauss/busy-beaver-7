(* SBC7_16173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16173_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1RE1LD_0LF0RA_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_16173_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0LA_0LE---_0LF0RE_1LA0RD_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_0RD0RA_0RE---_0RF0LE_1RA0LD_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_16173_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0LF_1LE1LA_0LG0LF_1LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_0RD0RF_1RE1RA_0RG0RF_1RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16173_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0LF_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16173_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0RG_1LA0RF_0RF1RD_0RC0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16173_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0RG_1LA0RF_0RF1RD_0RC0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16173_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD0RG_1LA0RF_0RF1RD_0RC0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16173_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1RF_1RE0RB_0LA1LC_0RD0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16173_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1RF_1RE0RB_0LA1LC_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16173_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD0LF_1LE0RG_0RC1RF_1LA0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16173_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD0RB_1LE1RA_0LF1RB_0LA1LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16173_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD0RB_1LE1RA_0LF1RB_1RE0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16173_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LC1RD_0RF0LA_0LA1RD_0LA0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16173_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LC1RD_0RF0LA_0LA1RD_0LA0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16173_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LC1RD_0RF0LA_0LA1RD_0LA0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
