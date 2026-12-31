(* SBC7_13308.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13308) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0LG_1RF1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_01 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0LG_1RF1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_02 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0LG_1RF1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_03 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0RE_1LD1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_04 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0RE_1RF0LD_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_05 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0RE_1RF1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_06 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0RE_1RF1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_07 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA1RD_0RE0RE_1RF1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13308_08 : ~halts (TM_from_str "1RB0LB_1LA0RC_0LD0RD_0LE---_1LB0RF_1RG1LG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_0RD0LD_0RE---_1RB0LF_1LG1RG_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_09 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13308_10 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD1RE_0LE---_0RG0LF_0RC1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13308_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_---0LD_1RE0LG_0RF0RG_1LD0RA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_---0RD_1LE0RG_0LF0LG_1RD0LA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13308_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LD0RC_1RA0LE_0LF0RC_1LG1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_0RD0LC_1LA0RE_0RF0LC_1RG1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13308_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LD0RC_1RA0LE_0LF1LA_1LG1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_0RD0LC_1LA0RE_0RF1RA_1RG1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13308_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LD0RC_1RA0LE_0LF1RA_1LG1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_0RD0LC_1LA0RE_0RF1LA_1RG1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
