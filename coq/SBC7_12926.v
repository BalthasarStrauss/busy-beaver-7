(* SBC7_12926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_00 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RF_0RE1LC_0LA1RC_0LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_01 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE0LF_0LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_02 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE0RD_0LA1RF_1RG---_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_03 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RF_0RE0LG_0LA1RC_0LA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_04 : ~halts (TM_from_str "1RB0LA_1LB0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12926_05 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_0RE1RA_0LC0RF_0RG1LE_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_06 : ~halts (TM_from_str "1RB0LA_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12926_07 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LA0LD_1LE0RG_1RB1LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0RA0RD_1RE0LG_1LB1RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12926_08 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LB1LD_0LE0RF_1LA0RB_0LB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0RB1RD_0RE0LF_1RA0LB_0RB0LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12926_09 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LF0LD_1RE0RB_0RD1LG_0LE0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0RF0RD_1LE0LB_0LD1RG_0RE0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12926_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF1RD_1LA1LD_---1RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE1RF_0RF---_0LA1RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF1LD_1RB1RA_0LD1RC_1LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12926_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LD_1RE1RF_0RF---_0LA1RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12926_14 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RC0RD_1RF0LE_1LA0LG_1RE1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
