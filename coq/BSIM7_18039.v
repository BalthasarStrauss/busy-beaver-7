(* BSIM7_18039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17430990153890 ops=20024027 p=12 *)
Lemma bsim_18039_00 : halts (TM_from_str "1RB0RE_0LC0LD_1LA0RB_1LG1LE_1RA1RF_0RA1LC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20024043). vm_cast_no_check (eq_refl (Some true)). Qed.
