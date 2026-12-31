(* SBC7_16339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16339_00 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1LG_1RE0LE_0LA1RE_1LC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1RG_1LE0RE_0RA1LE_1RC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16339_01 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RE_1LE1RA_0RA0LG_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16339_02 : ~halts (TM_from_str "1RB1LF_0LB1RC_1LB0RD_1RE0RG_0LF---_1RG0LF_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16339_03 : ~halts (TM_from_str "1RB1LF_0LB1RC_1LD0RD_0LA1RE_0RC0LD_0LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_1RD0LD_0RA1LE_0LC0RD_0RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16339_04 : ~halts (TM_from_str "1RB1LF_0LB1RC_1LD0RD_0LA1RE_0RC0LD_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_1RD0LD_0RA1LE_0LC0RD_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16339_05 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LE_1LC1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16339_06 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LE_1LC1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16339_07 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LE_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16339_08 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_0RF0LD_1LG0RC_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_0LF0RD_1RG0LC_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16339_09 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LG_1LC0RG_0LD1LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RG_1RC0LG_0RD1RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16339_10 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_1RE0RB_0RF1RA_1LG0RC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_1LE0LB_0LF1LA_1RG0LC_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16339_11 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16339_12 : ~halts (TM_from_str "1RB1LF_0LC---_0LF1LD_1RE0LA_1RF1RD_1LD0RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16339_13 : ~halts (TM_from_str "1RB1LF_0LC---_0RD0RB_1RE0RE_0LA1RF_0LG0RG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16339_14 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_0RE0RC_1LF1RA_0LG1RF_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
