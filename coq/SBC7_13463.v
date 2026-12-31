(* SBC7_13463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13463_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD---_1LE0LG_1RD1LF_1LB0LE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD---_1RE0RG_1LD1RF_1RB0RE_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13463_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD---_1LE0LG_1RD1LF_1LB0LE_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD---_1RE0RG_1LD1RF_1RB0RE_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13463_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LE_1LE1RF_1LA1LE_1RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13463_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RC_0LE0RD_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LC_0RE0LD_0LA1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13463_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LE_0RE0RG_0LF0LC_1RA1RF_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13463_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1RE_0RE1LG_0LF1RC_1RB0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13463_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1RE1LF_1LD0LG_1LB0LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_1LE1RF_1RD0RG_1RB0RD_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13463_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0LG_1RF0LB_1RB0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13463_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB0RG_1RF1RG_1RB0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13463_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RA_1LE0LG_1RF1LF_0LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0LA_1RE0RG_1LF1RF_0RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_13463_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RD_0RB0LA_1RF1RG_0LD1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G E [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13463_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RE_0RE0LG_1RF0LA_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0LE_0LE0RG_1LF0RA_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13463_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LG_1RF1RA_0LC0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13463_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LG_1RF1RA_0LE0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13463_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB0RG_1RF1RA_0LC0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
