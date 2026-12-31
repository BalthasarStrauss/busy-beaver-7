(* SBC7_15363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15363_00 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0LC1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0RC1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15363_01 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0LF1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0RF1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15363_02 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_1LA1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_1RA1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15363_03 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_1LF1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_1RF1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15363_04 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_1LF1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_1RF1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15363_05 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_1RB1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_1LB1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_15363_06 : ~halts (TM_from_str "1RB1LB_1LC1LD_1RE1LA_0RG0RE_---1RF_1RD0LG_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_15363_07 : ~halts (TM_from_str "1RB1LB_1LC1LD_1RE1LA_1RG0RE_---1RF_1RD0LG_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15363_08 : ~halts (TM_from_str "1RB1LB_1LC1LE_---0LD_1RA1LF_0LD0RE_0LG0LA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_---0RD_1LA1RF_0RD0LE_0RG0RA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15363_09 : ~halts (TM_from_str "1RB1LB_1LC1LE_---0LD_1RA1LF_0LD0RE_0LG1LA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_---0RD_1LA1RF_0RD0LE_0RG1RA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15363_10 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RC0RD_1LA0RB_0LF0LA_0LG---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_1LC0LD_1RA0LB_0RF0RA_0RG---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15363_11 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RC0RD_1LE0RB_0LF---_0LG1RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_1LC0LD_1RE0LB_0RF---_0RG1LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15363_12 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RD0LB_1RF0RE_1RD0LC_1RG1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_1LD0RB_1LF0LE_1LD0RC_1LG1RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15363_13 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RE1LD_1RB1RF_---0RD_0RG0LA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15363_14 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RC0RD_1LE0RB_0LA0RE_0LG---_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RF_1LC0LD_1RE0LB_0RA0LE_0RG---_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
