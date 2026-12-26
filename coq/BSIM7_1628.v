(* BSIM7_1628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28787865197876 ops=20625768 p=12 *)
Lemma bsim_1628_00 : halts (TM_from_str "1RB1RD_0RC0RE_1LD0RF_1LE0LD_1RC1LA_1LG1RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20625784). vm_cast_no_check (eq_refl (Some true)). Qed.
