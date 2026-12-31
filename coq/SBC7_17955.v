(* SBC7_17955.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17955) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17955_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LF_1RF1RE_1RB0RE_0RE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RF_1LF1LE_1LB0LE_0LE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17955_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_0RF1RE_1RB0RE_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_0LF1LE_1LB0LE_0RA0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17955_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RA_1LA0LG_---1RF_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LA_1RA0RG_---1LF_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17955_03 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RF_1LA0RB_0LG1RF_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LF_1RA0LB_0RG1LF_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17955_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LD_0LF1RE_1LF---_1RA0LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RD_0RF1LE_1RF---_1LA0RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_17955_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LA_1RC1LE_1RB0RF_0RG0RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RA_1LC1RE_1LB0LF_0LG0LE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_17955_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LA_1RC1LE_1RB0RF_1RG0RE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RA_1LC1RE_1LB0LF_1LG0LE_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_17955_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LA_1RF1LE_1RB0RE_1LB1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RA_1LF1RE_1LB0LE_1RB1LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_17955_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LA_1RF1LE_1RB0RE_1LE1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RA_1LF1RE_1LB0LE_1RE1LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_17955_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LF_1RC1LE_1RB0RE_0LG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RF_1LC1RE_1LB0LE_0RG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_17955_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_1RE1LE_1LB0RF_---0RA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_1LE1RE_1RB0LF_---0LA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_17955_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_1RE1LE_1LB0RF_---0RA_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_1LE1RE_1RB0LF_---0LA_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_17955_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_1RE1LE_1LE0RF_---0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_1LE1RE_1RE0LF_---0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17955_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LE_1RB1LG_1LG0LF_---0LA_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RE_1LB1RG_1RG0RF_---0RA_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17955_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RB1LG_1LG0LF_---0LA_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RE_1LB1RG_1RG0RF_---0RA_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.
