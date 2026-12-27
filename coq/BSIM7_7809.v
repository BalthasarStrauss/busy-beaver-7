(* BSIM7_7809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38472483934766 ops=31327764 p=12 *)
Lemma bsim_7809_00 : halts (TM_from_str "1RB1RF_0RC0LD_1LD1RG_1LE1LD_1RA0LD_1RA0RE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31327780). vm_cast_no_check (eq_refl (Some true)). Qed.
