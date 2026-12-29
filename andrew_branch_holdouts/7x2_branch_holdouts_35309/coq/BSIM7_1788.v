(* BSIM7_1788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10365683328 ops=5746798 p=6 *)
Lemma bsim_1788_00 : halts (TM_from_str "1RB1RD_0RC0RB_1LD0LG_1RE1RA_1LC1RF_0RD0LF_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 5746814). vm_cast_no_check (eq_refl (Some true)). Qed.
