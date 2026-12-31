(* SBC7_14242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14242_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_0LE0LA_1LC---_1RF1RA_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE1LA_1LF1LC_0LC---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_1RE1RA_1RF1RC_0RC---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14242_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE1LF_1RE1RF_0LC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_1RE1RF_1LE1LF_0RC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LA0RE_0RB0LD_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LA0RE_0RB0LE_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LA0RE_0RB0LG_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LE0RE_0RB0LE_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LE0RE_0RB0LF_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0RD_1LE0RE_0RB1LC_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14242_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1LD_1LE---_1RF1LC_0LC0RB_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA1RD_1RE---_1LF1RC_0RC0LB_1RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [0;1] [1] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1LD_1RC0RE_0RB1LC_1LA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_0RB0LE_1LA0RD_1LA1RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_1LA0RE_0RB0LF_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_1LA0RE_0RB0LG_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14242_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_1LE0RE_0RB0LE_1LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
