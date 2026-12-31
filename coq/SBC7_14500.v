(* SBC7_14500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14500_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1RA1LF_1RA0LB_1LG0LB_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_14500_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LE0LD_1RA1LB_1RD0LF_1LG---_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_14500_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA1LG_0RC1RD_1RD---_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14500_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA0LF_1LB1RD_0RE1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14500_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0RD_0LE1LD_1RA1LF_0RF0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14500_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RA0LD_1RE1RB_0LF0RC_1RB0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14500_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RD1LC_0RA0LE_0LF0RD_0LG---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14500_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD1LG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14500_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD1RG_0LG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14500_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF0RG_1RD1LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14500_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF1LA_1RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14500_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF1RG_1RD1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14500_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LE0LD_0LC---_1RF1RG_0LA0RE_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RE0RD_0RC---_1LF1LG_0RA0LE_0RG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14500_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LE0LD_0LC1LG_1RF0LA_0LD0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RE0RD_0RC1RG_1LF0RA_0RD0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14500_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LF0LD_0RE---_0LC1LA_1RA1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1RF0RD_0LE---_0RC1RA_1LA1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
