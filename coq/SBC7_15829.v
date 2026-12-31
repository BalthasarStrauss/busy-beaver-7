(* SBC7_15829.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15829) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15829_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RC_0RD0RG_1LB0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15829_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RC_0RD0RG_1LB0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15829_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RC_0RD0RG_1LB1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15829_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RC_0RD0RG_1LB1LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15829_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RC_0RD0RG_1LB1LD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15829_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RC_0RD0RG_1LB1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15829_06 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RC_0RD0RG_1LB1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15829_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_0RD---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15829_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_0RD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15829_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_0RD---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15829_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_1RB---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15829_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1RC_1LF1RE_1LA0RC_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_0RD1LC_1RF1LE_1RA0LC_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15829_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LF1LE_0RA0LG_0LE0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA---_1RF1RE_0LA0RG_0RE0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15829_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LF1LE_0RA0LG_0LE1RD_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA---_1RF1RE_0LA0RG_0RE1LD_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15829_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LE_1LF0LA_0LG1RB_0LC---_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RE_1RF0RA_0RG1LB_0RC---_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
