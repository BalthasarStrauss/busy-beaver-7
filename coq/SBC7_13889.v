(* SBC7_13889.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13889) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13889_00 : ~halts (TM_from_str "1RB0LE_0RC0LE_0RD0LF_1RE1RG_1LB1RB_1LA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13889_01 : ~halts (TM_from_str "1RB0LE_0RC0LE_0RD1LF_1LE1RB_1LA1LC_0LG---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_0LD1RF_1RE1LB_1RA1RC_0RG---_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A G [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD0RG_0RA1RE_1LF0RB_1RC1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13889_03 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RA_0LA1RF_0RC1LD_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_04 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RA_0LA1RF_0RC1LD_0RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13889_05 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RE_0LA0RF_1RF0RG_0RD1LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_06 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA---_0RC1RD_0RG0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_07 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RB_0RC0LE_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_08 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC0LB_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_09 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_10 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC0LE_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_11 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC0RG_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_12 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC1RG_0RD0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_13 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC1RG_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13889_14 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC1RG_0RD1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
