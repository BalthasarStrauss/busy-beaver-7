(* SBC7_13577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13577_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RA_1RF1LE_0RA1LE_---0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13577_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RA_1RF1RE_0RA1LE_---0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13577_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RC_0LF1LE_0RA0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LC_0RF1RE_0LA0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13577_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RD_0RE1RE_0RB0LF_1LA1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13577_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RD_1RF1RE_0LE1LA_0LB0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13577_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RF_1RE1LA_1RC0RE_0RA0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_13577_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LC_0LE1LB_0RA1LF_1LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RC_0RE1RB_0LA1RF_1RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_13577_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LC_0LE1LB_0RA1LF_1LA1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RC_0RE1RB_0LA1RF_1RA1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_13577_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LC_0LE1LB_1LB1LF_1LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RC_0RE1RB_1RB1RF_1RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13577_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0RA_0LE---_0LF1LE_1RF1RB_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=1 *)
Lemma sbc7_13577_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD1LE_0LC---_1LF0LF_1RG1LA_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13577_11 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LE_1LE0RE_0LB0LF_0RG---_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RE_1RE0LE_0RB0RF_0LG---_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13577_12 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LE_1LE0RE_0LB1RF_0RG---_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RE_1RE0LE_0RB1LF_0LG---_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13577_13 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LE_1LE1LF_0LB1RF_0RG---_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RE_1RE1RF_0RB1LF_0LG---_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13577_14 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB0RE_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB0LE_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
