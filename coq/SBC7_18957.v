(* SBC7_18957.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18957) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18957_00 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18957_01 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18957_02 : ~halts (TM_from_str "1RB0RD_0RC1RF_1RD1RG_1LE1LE_1LA0LD_1RB0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18957_03 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RE_0LE0RB_1RF0LF_0RC0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18957_04 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LD_1RE1LF_0LD---_1LA0LD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18957_05 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LE_0LC1RF_1LC1RE_1RF0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_18957_06 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD0LG_1RE0LF_1RF---_0RA1RE_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [0;0;1] [1] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=1 *)
Lemma sbc7_18957_07 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD0LG_1RE1RF_1RF---_0RA0RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18957_08 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LA1RD_0RE0LF_1LC0RC_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RA1LD_0LE0RF_1RC0LC_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18957_09 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LA1RD_0RE0LF_1LC0RC_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RA1LD_0LE0RF_1RC0LC_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18957_10 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18957_11 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LA1RC_0RE0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18957_12 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LA1RC_1RB0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18957_13 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LA1RC_1RB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18957_14 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LF1RC_1RB0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
