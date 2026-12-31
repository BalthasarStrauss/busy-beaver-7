(* SBC7_18936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18936_00 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_0LF---_1RC1RC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18936_01 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_0LF---_1RE1RC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_02 : ~halts (TM_from_str "1RB0RC_1RC1RG_1RD1LE_1LA0LE_0LF0RA_1RC0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18936_03 : ~halts (TM_from_str "1RB0RD_0LB0LC_0LD0RG_1RE1LF_0RF0LA_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_0RD0LG_1LE1RF_0LF0RA_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_04 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LA1RD_0RE0LF_1LC0RC_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_1RA1LD_0LE0RF_1RC0LC_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_05 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LA1RD_0RE0LF_1LC0RC_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB0RC_1RA1LD_0LE0RF_1RC0LC_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_06 : ~halts (TM_from_str "1RB0RD_0LB0LC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_07 : ~halts (TM_from_str "1RB0RD_0LB0LC_1RD1LF_0RE1LG_1LF1RC_0LC1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_08 : ~halts (TM_from_str "1RB0RD_0LB0RC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_09 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF0RE_1LA---_0LA1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_10 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LC_0RF1RE_1LC---_0LA1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_11 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RD0LD_0RF0RE_0LF---_1LG1RC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18936_12 : ~halts (TM_from_str "1RB0RD_0LB1RC_0RD1RF_1LE0LD_1LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_13 : ~halts (TM_from_str "1RB0RD_0LB1RC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18936_14 : ~halts (TM_from_str "1RB0RD_0LC---_---0LD_0RE1LF_1LF1RG_0LG0RA_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
