(* SBC7_19275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19275_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0RE_0LC0RA_0LF---_0LA1RF_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19275_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0RE_0LC1LG_0LF---_0LA0RG_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19275_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LE_1LE---_1LG0LF_0RE1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1RE_1RE---_1RG0RF_0LE1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19275_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LE_1LE---_1LG0LF_1LA0RB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1RE_1RE---_1RG0RF_1RA0LB_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19275_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LE_1LE---_1LG0LF_1RB1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1RE_1RE---_1RG0RF_1LB1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=111110 d1=111111 d1a=111 *)
Lemma sbc7_19275_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RF_0LE0RA_0LA0LF_1RA0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A A F [0] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110010 d1=110110 d1a=- *)
Lemma sbc7_19275_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RF_1LE---_1LG0LF_1LA0RB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LF_1RE---_1RG0RF_1RA0LB_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19275_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RF_1LE---_1LG0LF_1LA1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LF_1RE---_1RG0RF_1RA1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19275_08 : ~halts (TM_from_str "1RB0RG_1RC0RB_0RD0LC_1LE1RG_1LF0LG_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19275_09 : ~halts (TM_from_str "1RB0RG_1RC0RB_0RD0LC_1LE1RG_1LF1LA_0RE0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19275_10 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1RF_1RB1LE_1RA0LC_0RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19275_11 : ~halts (TM_from_str "1RB0RG_1RC0RC_0RD0LG_0LE0RA_1LF---_1RD1LA_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19275_12 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RA_1LE0LD_0LA0LF_0LC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LA_1RE0RD_0RA0RF_0RC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19275_13 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19275_14 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
