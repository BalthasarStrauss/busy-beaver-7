(* SBC7_14461.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14461) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14461_00 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LA_0LE0RE_1RA1LC_1LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RA_0RE0LE_1LA1RC_1RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14461_01 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LA_0LE0RE_1RA1LC_1RD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RA_0RE0LE_1LA1RC_1LD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14461_02 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LA_0LE1LD_1RA0LC_1LA0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RA_0RE1RD_1LA0RC_1RA0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_14461_03 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LC_1LE0RC_1LA0LC_1LA1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RC_1RE0LC_1RA0RC_1RA1LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_14461_04 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LE_1LA0LC_1LC0RC_1LA1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RE_1RA0RC_1RC0LC_1RA1LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_14461_05 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LE_1LA0LC_1LC1LC_1LA1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RE_1RA0RC_1RC1RC_1RA1LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_14461_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LE_1LA0LC_1RC1LC_1LA1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RE_1RA0RC_1LC1RC_1RA1LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14461_07 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RA_0RB0LE_1LA0LD_0RD---_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14461_08 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD0RC_0RE1LG_1LF0RA_1RD---_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14461_09 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RE_1RF0LC_1LD---_1RA0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14461_10 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_0LG1LE_---0LF_1LC0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14461_11 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_1RA1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14461_12 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RG_1RB1LE_---0LF_1LC0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_14461_13 : ~halts (TM_from_str "1RB0LG_1RC1RG_0RD1RA_1LE0RB_1LF---_0LA1RF_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14461_14 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0LF_0LF0LE_0RA0LC_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
