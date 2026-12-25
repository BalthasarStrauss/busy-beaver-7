(* BSIM7_1286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23096173069323 ops=20994840 p=10 *)
Lemma bsim_1286_00 : halts (TM_from_str "1RB0RF_0RC1RE_1LD1RG_0LE0LD_1RA1LD_0RE1LC_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20994856). vm_cast_no_check (eq_refl (Some true)). Qed.
