(* SBC7_13464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13464_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB0RG_1RF1RA_1RC0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13464_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RG_1RF1RA_0LC0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13464_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LC_0RB1RG_1RF1RA_1LE0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13464_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LD_1LA0RF_1RA1RC_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13464_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RG_0RB0LG_1RF---_1RG0RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13464_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RG_0RB0LG_1RF---_1RG1RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13464_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RG_0RB1RB_1RF1RG_1RB0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13464_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD---_1LB0LG_1LG0LF_0RA1RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD---_1RB0RG_1RG0RF_0LA1LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13464_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1LB0RB_1RA1RF_1RG0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13464_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1LB0RB_1RG1RF_0LC0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13464_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1LB0RB_1RG1RF_1RB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13464_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1RD1LC_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13464_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1RD1LE_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13464_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1RE0LB_1RF1LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13464_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_1RE1RA_1RF1LC_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
