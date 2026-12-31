(* SBC7_13563.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13563) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13563_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1RG_0LF1RB_1LD0RD_0RA0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13563_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1RG_0LF1RB_1LD0RD_0RA0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13563_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1RG_0LF1RB_1LD0RD_0RA0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13563_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE---_0RC1LF_1RC1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13563_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE1LC_0RC1LF_0LG0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13563_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LG_0LE---_0RG1LF_1RG0RC_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13563_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0LG_0LF1LE_1RC1LC_1RA---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0RG_0RF1RE_1LC1RC_1LA---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13563_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LA0LB_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13563_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LA0RD_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13563_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LA0RG_0RB0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13563_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LA1LC_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13563_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LA1RG_0RB0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13563_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LA1RG_0RB0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13563_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LA1RG_0RB1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13563_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RD_1LA1RE_1LF0RG_0RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
