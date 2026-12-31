(* SBC7_19003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19003_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_1RE1RA_0LC0LG_1LC1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19003_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LF_1RE1RG_0LC1RB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19003_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LG_0LE0RB_0RD1RF_1LC0LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19003_03 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LG_0RE1RA_1RF1RB_0LC---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19003_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LG_1RE1RA_1LF1RB_---0RC_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19003_05 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA0RF_0LF---_0LG0LA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19003_06 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA1RE_0LF0RF_0LG---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19003_07 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA1RF_0LF---_0LG0RC_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19003_08 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA1RF_0LF---_0LG0RC_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19003_09 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RA_0LA1RF_0LF---_0LG0RF_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19003_10 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RF_0LA0RG_0LC---_0RD0RE_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_19003_11 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD1RG_1LA1RG_1LF0LE_0LD0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19003_12 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RA_1LE0LG_1RB0LF_1LC1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LA_1RE0RG_1LB0RF_1RC1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19003_13 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RF_0LA0LD_0LF---_0LG1RA_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LF_0RA0RD_0RF---_0RG1LA_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19003_14 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RF_0LA0LD_0LF---_0LG1RA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LF_0RA0RD_0RF---_0RG1LA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
