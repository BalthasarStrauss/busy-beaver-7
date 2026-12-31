(* SBC7_13951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13951_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_1LA1RG_1LF0RA_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_1RA1LG_1RF0LA_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13951_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RB_1LA0LB_1RF0LF_1RD0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13951_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RB_1LA1LB_1RF0LF_1RD0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13951_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RF_1LA1LF_0LD0RC_0RA1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13951_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RF_1LA1LF_0LD0RG_0RA1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13951_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RF_1LA1RB_1LF0LB_0LB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13951_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_0LE---_1LA1LB_0LF1RE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13951_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_0RE0RF_1LB1RC_0LC0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13951_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA0LF_1LC1RD_0LA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA0RF_1RC1LD_0RA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13951_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RA_0LA1LA_0RF0LG_1LD---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13951_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RA_0LA1LD_0RF0LG_1LD---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13951_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RA_0LA1RE_0RF0LG_1LD---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13951_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RA_0LA1RE_0RF0LG_1LD---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13951_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RA_0LA1RE_0RF0LG_1LD---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13951_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RA_0LA1RE_0RF0LG_1LD---_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
