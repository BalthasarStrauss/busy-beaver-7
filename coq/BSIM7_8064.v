(* BSIM7_8064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22865838906 ops=30323673 p=8 *)
Lemma bsim_8064_00 : halts (TM_from_str "1RB0LA_1LC0RE_1RA0LD_1LA0LD_0RE1RF_0RC0RG_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30323689). vm_cast_no_check (eq_refl (Some true)). Qed.
