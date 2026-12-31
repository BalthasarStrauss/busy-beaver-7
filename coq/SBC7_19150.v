(* SBC7_19150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19150_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RG_0LG1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19150_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RG_1RB1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19150_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RG_1RB1RF_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19150_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1LE0LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1RE0RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19150_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1LE0LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1RE0RA_1LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19150_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1LE0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1RE0RA_1LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19150_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1RD0LA_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1LD0RA_0RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19150_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1RD0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1LD0RA_1LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19150_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1RG0LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1LG0RA_1LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19150_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LF_0RB---_1RG0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE0RF_0LB---_1LG0RA_1LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19150_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LD_1LE---_0LF1LE_1RA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19150_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LB---_1RF1LC_0RB---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19150_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LB---_1RF1LC_0RB1LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19150_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LB---_1RF1RD_0RB1LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19150_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LB1LC_1RF0LF_0RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
