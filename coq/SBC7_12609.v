(* SBC7_12609.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12609) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12609_00 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE1RD_0RF0RB_0RA1LF_0LG1LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12609_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1LG_0RA0RF_1RA---_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12609_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0LF_1RC0RB_0RG1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_03 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LG_1RE1RF_0LF0LA_0RA1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LG_1RE1RF_0LF1LC_0RA1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_05 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0RF_1LE0RG_0LB0RA_0LD---_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_06 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LA1LD_0LE0RD_1RB1LF_0LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_07 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LA1LD_0LE0RD_1RB1LF_0LB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=100 d1a=- *)
Lemma sbc7_12609_08 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD1RD_1RE0RF_1LB0RG_1LE0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;1] [1] [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_09 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LE_1LE1RG_0LB0LC_0LE---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12609_10 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB1RF_1RD0LC_1RG0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_11 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RG0LD_1LA1LG_1RF1LG_1LC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1LG0RD_1RA1RG_1LF1RG_1RC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12609_12 : ~halts (TM_from_str "1RB0RD_0LC0RG_0RE0RD_1LB0LD_0LF---_1LA1RC_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_0LE0LD_1RB0RD_0RF---_1RA1LC_1LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12609_13 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RE1LD_1LB1LC_1LF0LG_1RA---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LE_0LE1RD_1RB1RC_1RF0RG_1LA---_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12609_14 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LE0RD_1LB1RB_1RF0RD_1RA---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
