(* SBC7_20303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20303_00 : ~halts (TM_from_str "1RB1RF_0RC1RE_1RD1LA_1LC---_0RB0RF_0LG0RB_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20303_01 : ~halts (TM_from_str "1RB1RF_0RC1RF_0LD---_1LE0RA_0RF1LA_1RD0LG_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20303_02 : ~halts (TM_from_str "1RB1RF_0RC1RF_0LD0LG_1LE0LB_1RA1LC_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LF_0RD0RG_1RE0RB_1LA1RC_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20303_03 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RA1LD_0LE---_1RC0LC_0RG0RD_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20303_04 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RA1LD_0LE---_1RC0LC_0RG1RC_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20303_05 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RA1LD_0LE---_1RC0LC_0RG1RG_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20303_06 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RA1LD_0LE0RC_1RC1RB_0RD1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20303_07 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RA1LD_0LE1RB_1LC0RC_1RG---_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20303_08 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD1LC_1RE1RB_0LA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20303_09 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD1LC_1RE1RB_0LD1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20303_10 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD1LC_1RE1RB_0LE1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20303_11 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD1LC_1RE1RB_1LC1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20303_12 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD1LC_1RE1RB_1LF1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20303_13 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD1LC_1RE1RB_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20303_14 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LF_0RE0RG_0LA1RC_0RE0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
