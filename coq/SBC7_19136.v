(* SBC7_19136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19136_00 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0LE0LC_0LF1LG_0RB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_0RE0RC_0RF1RG_0LB0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19136_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0LE0LC_1LC1LG_0RG---_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_0RE0RC_1RC1RG_0LG---_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19136_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_0LF1LG_0RB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_0RF1RG_0LB0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19136_03 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_1LE0LC_1LC1LF_1RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_1RE0RC_1RC1RF_1LA0LG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19136_04 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE1LD_0LB---_0RA1LF_0LG0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RE1RD_0RB---_0LA1RF_0RG0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19136_05 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RA0LG_0LC---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19136_06 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RA0LG_0LG---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19136_07 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RA0LG_1RB---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19136_08 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RA0LG_1RB---_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19136_09 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RE1RF_1RB0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19136_10 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RF1RC_0LC1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19136_11 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RF1RC_1RB0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19136_12 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RF1RC_1RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19136_13 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RF1RC_1RB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19136_14 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LG_1RA1RC_0LE---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
