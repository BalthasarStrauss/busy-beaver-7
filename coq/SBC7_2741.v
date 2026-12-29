(* SBC7_2741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2741_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG0LD_1LA---_1RF1RC_0RB0RF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_2741_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG0LD_1LE1LC_1RF1RE_0RB1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2741_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1RE_0LB0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1LE_0RB0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2741_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1RE_0LB0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1LE_0RB0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2741_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1RE_0LB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1LE_0RB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2741_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1RE_0LB0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1LE_0RB0RA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2741_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1RE_0LB0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1LE_0RB0RA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2741_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LF_1RB1RE_0LB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RG1RD_1RA1RF_1LB1LE_0RB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_2741_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1LB_1RF1RA_1RG1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_2741_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1LB_1RF1RA_1RG1RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_2741_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1LB_1RF1RA_1RG1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2741_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1LA0RG_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2741_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1LA0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2741_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1LC0RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2741_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA0LD_1LA1RC_1RF---_1LC0RG_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
