(* SBC7_13652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13652_00 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD1RG_1RE0RG_0LF---_1LA1LF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13652_01 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LC1RD_0RE0LB_1LF1RG_0LA---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13652_02 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LC1RD_0RE0LB_1LF1RG_0LA---_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13652_03 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD---_1LE1RF_1LA0LE_0RG0RA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD---_1RE1LF_1RA0RE_0LG0LA_0RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13652_04 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD1LG_1LE1RF_1LA0LE_0LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD1RG_1RE1LF_1RA0RE_0RC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13652_05 : ~halts (TM_from_str "1RB0LD_0RC0RD_0RD---_1LE1RF_0LF0RA_0RG1RD_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13652_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0LE_1LC0RE_0RF1LG_0LC0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA0RE_1RC0LE_0LF1RG_0RC0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_13652_07 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0LF_1LC1RE_0LE0RF_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA0RF_1RC1LE_0RE0LF_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_13652_08 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0RD_0RE0LG_1RF---_0LG1RA_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13652_09 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0RG_1LE0RE_0LF1RB_0RA0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13652_10 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0RG_1LE1RF_0LF0RA_0RC1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13652_11 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA1LG_0LE1RE_0RF0RA_1LC1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA1RG_0RE1LE_0LF0LA_1RC1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13652_12 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD0RF_1LE0RA_1LA1LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD0LF_1RE0LA_1RA1RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_13652_13 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_0LE0RA_1LF0LE_1LA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_0RE0LA_1RF0RE_1RA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_13652_14 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_0LE0RA_1LF0LE_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_0RE0LA_1RF0RE_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
