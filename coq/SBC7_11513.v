(* SBC7_11513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11513_00 : ~halts (TM_from_str "1RB1RE_0LC0LD_0LE1LD_0LC1RB_1RF1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11513_01 : ~halts (TM_from_str "1RB1RE_0LC0LD_0LE1LD_0LC1RB_1RF1RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11513_02 : ~halts (TM_from_str "1RB1RE_0LC0LD_0RF1RD_0LE---_1LG0RF_1RE0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RD_0LF1LD_0RE---_1RG0LF_1LE0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11513_03 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LF1RD_0LA---_0RB0RF_1RG1LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11513_04 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RB1RD_0LE---_1LG0RF_1RE0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RD_1LB1LD_0RE---_1RG0LF_1LE0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11513_05 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LD_1RF---_0RG0RD_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11513_06 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LD_1RF---_0RG0RD_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11513_07 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LD_1RF---_0RG0RD_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11513_08 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LD_1RF---_1RG0RD_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11513_09 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LD_1RF---_1RG0RD_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11513_10 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LD_1RF---_1RG0RD_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11513_11 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LD_1RF---_1RG0RD_1LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11513_12 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LF_1RF---_0RG0RD_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11513_13 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LF_1RF---_0RG0RD_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11513_14 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RD1LB_0RA0LG_0RF---_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
