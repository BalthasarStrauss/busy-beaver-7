(* SBC7_13546.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13546) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13546_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LF0RE_1RC1RG_---0LC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13546_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_1LF0RE_1RC1RG_---0LC_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=110 d1=100 d1a=- *)
Lemma sbc7_13546_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0RA_1LA1LF_1RA0LD_---1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD0LA_1RA1RF_1LA0RD_---1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [1;1] [1] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13546_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LF0RD_---0LE_0RB1LG_1RG1RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RF0LD_---0RE_0LB1RG_1LG1LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13546_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LC_0RB0LG_0RF---_0LA0RD_0LE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13546_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LC_0RB0LG_0RF---_0LA0RD_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13546_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LC_0RB0LG_0RF---_1LG0RD_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13546_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LC_0RB0LG_0RF---_1LG0RD_0LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13546_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD1LD_0RB0LG_0RD1RF_1RG---_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13546_09 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD1LD_0RB0LG_0RD1RF_1RG---_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13546_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_0LE0RF_1LA0RD_0RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_0RE0LF_1RA0LD_0LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13546_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_1LE1LB_1LF0RB_0RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_1RE1RB_1RF0LB_0LE0LG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A C [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13546_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD0RA_1RE0RB_0LE1LA_0LF0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD0LA_1LE0LB_0RE1RA_0RF0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13546_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD1LB_1RE1LG_0RB0RF_0RB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD1RB_1LE1RG_0LB0LF_0LB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13546_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RA0LD_0LE0RG_1RC1LC_1LD0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
