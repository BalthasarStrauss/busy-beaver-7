(* SBC7_20030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20030_00 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RD1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=000110 d1a=- *)
Lemma sbc7_20030_01 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1LE_0RA0LC_0LF0RD_0LB0RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A E [0] [0] [1;0] [0] [0;1;0;1;1;0] [0;0;0;1;1;0] [1;0;1;0;1;0] (@nil Sym) [1;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20030_02 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RD_0RB0LE_1LC1LF_0LA0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20030_03 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_0LA0LE_1LC1LD_0RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20030_04 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RC_1LE0RB_1RE0LF_0LA1LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20030_05 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RC_1LE0RB_1RE0LF_0LA1LE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_20030_06 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_20030_07 : ~halts (TM_from_str "1RB1RA_1RC1LA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20030_08 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD0RG_1LE0RB_1RE0LF_0LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20030_09 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1RG_1LE0RB_1RE0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20030_10 : ~halts (TM_from_str "1RB1RA_1RC1LF_1RD1RC_1LE0RB_---0LB_1RF0LG_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_20030_11 : ~halts (TM_from_str "1RB1RA_1RC1RA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20030_12 : ~halts (TM_from_str "1RB1RA_1RC1RB_0RD0RE_1LE1RF_0LF---_1RC0LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20030_13 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_1RG1LD_0RB0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20030_14 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_1RG1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
