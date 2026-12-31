(* SBC7_17030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17030_00 : ~halts (TM_from_str "1RB1RE_0RC1LC_0LD1RA_1LB1LG_0RC0RF_1LC---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17030_01 : ~halts (TM_from_str "1RB1RE_0RC1LC_0LD1RA_1LB1LG_0RC1RF_1LG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17030_02 : ~halts (TM_from_str "1RB1RE_0RC1LC_0LD1RA_1LB1LG_0RC1RF_1LG---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_03 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD0RD_0LA0RF_0LB---_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD0LD_0RA0LF_0RB---_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_04 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD0RD_0LA1RF_0LB0LG_0LC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD0LD_0RA1LF_0RB0RG_0RC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17030_05 : ~halts (TM_from_str "1RB1RE_0RC1LD_0LD1RA_0LA0RG_0RF0LE_1LG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17030_06 : ~halts (TM_from_str "1RB1RE_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17030_07 : ~halts (TM_from_str "1RB1RE_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB---_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_08 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RD_0RG0LA_0LF0LE_---1LA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_09 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_---0LA_0LF0LE_0RG1LA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_10 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_---0LA_0LF0LF_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_11 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_0LE0LB_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_12 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_0LE0LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_13 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_0LE0LB_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17030_14 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_0LF0LA_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
