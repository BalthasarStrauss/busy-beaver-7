(* SBC7_13628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13628_00 : ~halts (TM_from_str "1RB0LD_0LC1RB_1LF1RD_0RE0LB_1RC0RE_---0LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13628_01 : ~halts (TM_from_str "1RB0LD_0LC1RB_1RF1RD_1LE1RC_0LB0RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13628_02 : ~halts (TM_from_str "1RB0LD_0LC1RB_1RG1LA_1LE0LB_1LF0RF_0LC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LB_1LG1RA_1RE0RB_1RF0LF_0RC0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13628_03 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RE0LD_1LA1RD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13628_04 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RE0LD_1LA1RD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13628_05 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RG0RD_1LE---_0LF0RF_0LC0RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A C [0] [0] [0;1;0] [0] [0;0;1;1;0] [1;0;1;1;0] [0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13628_06 : ~halts (TM_from_str "1RB0LD_0LC1RD_0LF0RD_1RE0LF_1RC0RG_1LA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13628_07 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LB0RD_1RE0LF_1RC0RG_1LA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13628_08 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LD0RD_0RE0RG_1LF1RA_0LC---_0LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13628_09 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LF0RD_0RE1LG_1LB1RA_0RE1LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13628_10 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LF0RD_0RE1RG_1LB1RA_0RE1LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13628_11 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LF1RD_0RE0LB_1RC0RE_---0LG_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13628_12 : ~halts (TM_from_str "1RB0LD_0LC1RD_1RF1RD_1LE1RC_0LB0RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13628_13 : ~halts (TM_from_str "1RB0LD_0LC1RE_---0LD_0RE1LD_1RF1LA_1RA0RG_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13628_14 : ~halts (TM_from_str "1RB0LD_0LC1RE_---0LD_0RE1LD_1RF1LA_1RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
