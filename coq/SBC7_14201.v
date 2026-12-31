(* SBC7_14201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14201_00 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LG0RD_0LA1RE_1LA1RB_1LB0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RG0LD_0RA1LE_1RA1LB_1RB0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14201_01 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RA0RD_0LA1RE_1LA1RB_1LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LA0LD_0RA1LE_1RA1LB_1RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14201_02 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RA0RD_0LE0RE_1LB1RA_0LG1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LA0LD_0RE0LE_1RB1LA_0RG1RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14201_03 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE0RD_0LA1RE_1LA1RB_1LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE0LD_0RA1LE_1RA1LB_1RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=000100 d1=010100 d1a=01 *)
Lemma sbc7_14201_04 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LA_0LD0LB_1LD1LA_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE1RA_0RD0RB_1RD1RA_1LC0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D B [1] [0] [1;0] [0] [0;0;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14201_05 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LD_1RE1LG_0LA0RC_1RA---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE1RD_1LE1RG_0RA0LC_1LA---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14201_06 : ~halts (TM_from_str "1RB0LF_1LC0LE_---0LD_1RA0LA_1RD0RE_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14201_07 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RB0RD_0RG1RE_1LA1RD_0LC1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B E [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14201_08 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RF0LD_1RA1LG_---0RB_0LD0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_0LF0RD_1LA1RG_---0LB_0RD0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14201_09 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RG0LD_1RA0LA_1RD0RE_1RB0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14201_10 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LA1LD_1LE0RE_0RA0RG_1LC---_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14201_11 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RA0LD_1RA0LA_1RC0RE_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14201_12 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RA1LD_1LE---_0RA0RG_0LB1RG_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14201_13 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LD_1LA0RG_0LA0RF_1LB---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_1LD0RD_1RA0LG_0RA0LF_1RB---_1LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14201_14 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LD_1RA0LA_---0RC_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
